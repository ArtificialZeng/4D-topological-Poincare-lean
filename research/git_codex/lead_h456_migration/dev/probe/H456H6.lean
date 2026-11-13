import H456H4H5
import RevH3R4Initial
import RevH3R4Consumers

/-!
RR4-4: frozen H6 migrations for the original BlueprintR3 and H2 core consumers.
Original theorem INCOMPLETE. No exchanged chunk, final belt, normalization or
product is constructed here. The original API cannot use the port's H3 data
without a type transport: its local ActionR4 explicitly records the SAME H6
sphere/embedding/level/pairing obligations, with the numerical initialEmpty law.
The port API consumes H3.FinalBeltDataR4 and CellularExportR4 directly.
The old complex carrier is retained under movedComplexAscending; only matched
intersection carriers are compared with final belts. No global equality is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H456.LegacyH6
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open Section10RequestBridge Section10H6 ProperCobordism
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M}

/-- Explicit normalized H6 consumer data for the legacy blueprint type.
The initial equation must be supplied by its normalized initial-pair producer. -/
structure ActionR4 (I : WhitneyActionR3 (N.toLegacy X) H M) where
  belt : ∀ i, AIndex T i → C(Sphere2, W U)
  belt_embedding : ∀ i a, Topology.IsEmbedding (belt i a)
  belt_level : ∀ i a, range (belt i a) ⊆ T.M2 i
  honest : ∀ i j, range (belt i (.inl j)) = Section10H6.movedAscending I i (.inl j)
  final_pairing : ∀ i k a,
    Section10H6.movedDescending I i k ∩ range (belt i a) =
      Section10H6.movedDescending I i k ∩ Section10H6.movedAscending I i a ∧
    (N.matching i k = a → ∀ p,
      Section10H6.movedDescending I i k ∩ Section10H6.movedAscending I i a = {p} →
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
        (range (belt i a)) (Section10H6.movedDescending I i k) p))
  initialEmpty : (B.raw.Bhandles 0).three = 0

def movedDescending (F : ActionR4 I) (i : ℕ) (k : Fin (B.raw.Xhandles i).three) : Set (W U) :=
  Section10H6.movedDescending I i k
/-- Retained complex-based carrier, used only by the intermediate delta calculation. -/
def movedComplexAscending (F : ActionR4 I) (i : ℕ) (a : AIndex T i) : Set (W U) :=
  Section10H6.movedAscending I i a
/-- H6-facing ascending carriers are the final sphere ranges, for EVERY column. -/
def movedAscending (F : ActionR4 I) (i : ℕ) (a : AIndex T i) : Set (W U) :=
  range (F.belt i a)
def ActionR4.removed (F : ActionR4 I) (i : ℕ) : Set (W U) := I.removed i
def ActionR4.added (F : ActionR4 I) (i : ℕ) : Set (W U) := I.added i

theorem ActionR4.pairing_eq (F : ActionR4 I) (i : ℕ) (k) (a : AIndex T i) :
    movedDescending F i k ∩ movedAscending F i a =
      movedDescending F i k ∩ movedComplexAscending F i a := by
  exact (F.final_pairing i k a).1

theorem ActionR4.pairing_transverse (F : ActionR4 I) (i : ℕ) (k) (a : AIndex T i)
    (hm : N.matching i k = a) (p : W U)
    (he : movedDescending F i k ∩ movedComplexAscending F i a = {p}) :
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
      (movedAscending F i a) (movedDescending F i k) p) := by
  exact (F.final_pairing i k a).2 hm p he

theorem ActionR4.final_delta (F : ActionR4 I) (i : ℕ) (k) (a : AIndex T i) :
    (N.matching i k = a → ∃ p,
      movedDescending F i k ∩ movedAscending F i a = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
        (movedAscending F i a) (movedDescending F i k) p)) ∧
    (N.matching i k ≠ a → Disjoint (movedDescending F i k) (movedAscending F i a)) := by
  have hd : (N.matching i k = a → ∃ p,
      movedDescending F i k ∩ movedComplexAscending F i a = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
        (movedComplexAscending F i a) (movedDescending F i k) p)) ∧
      (N.matching i k ≠ a → Disjoint (movedDescending F i k) (movedComplexAscending F i a)) := by
    rcases a with a | (a | a) <;> exact I.delta i k _
  constructor
  · intro hm
    obtain ⟨p, he, _⟩ := hd.1 hm
    exact ⟨p, (F.pairing_eq i k a).trans he, F.pairing_transverse i k a hm p he⟩
  · intro hm
    rw [Set.disjoint_iff_inter_eq_empty]
    exact (F.pairing_eq i k a).trans (Set.disjoint_iff_inter_eq_empty.mp (hd.2 hm))

/-- Derived, rather than postulated as a removal equation. -/
theorem ActionR4.removed_zero (F : ActionR4 I) : F.removed 0 = ∅ := by
  exact Section10H6.RevH3R4InitialLegacy.removed_empty F.initialEmpty I

/-- The successor addition is unchanged, including at the initial chunk. -/
theorem ActionR4.added_eq_successor (F : ActionR4 I) (i : ℕ) :
    F.added i = ⋃ k, (I.Bmove (i+1)).map 1 '' B.BhandleTrace (i+1) k := rfl

theorem ActionR4.exchanged_zero (F : ActionR4 I) :
    exchangedCarrier (B.raw.z 0).carrier (F.removed 0) (F.added 0) =
      exchangedCarrier (B.raw.z 0).carrier ∅ (F.added 0) := by rw [F.removed_zero]

/-- Migrated record, preserving the old geometry and side markings, with final belts
for all presentation columns and transverse kept points on the actual final belts. -/
structure ExchangedChunkR4 (F : ActionR4 I) (i : ℕ) where
  triad : RelTriad U
  certificate : TopCertificate triad
  exchange : triad.carrier = exchangedCarrier (B.raw.z i).carrier (F.removed i) (F.added i)
  side_eq : triad.side = (B.raw.z i).side
  side_chart_eq : ∀ (x : triad.side) (hx : x.val ∈ (B.raw.z i).side),
    Section10H6.sideCoordinate triad x = Section10H6.sideCoordinate (B.raw.z i) ⟨x.val,hx⟩
  presentation : CancellingPresentation triad
  threeIndex : Fin presentation.three ≃ Fin (B.raw.Xhandles i).three
  twoIndex : Fin presentation.two ≃ AIndex T i
  matching_eq : ∀ k, twoIndex (presentation.matching k) = N.matching i (threeIndex k)
  descending_eq : ∀ k, presentation.attachingSphere k = movedDescending F i (threeIndex k)
  ascending_eq : ∀ j, presentation.beltSphere j = movedAscending F i (twoIndex j)
  kept : ∀ k, presentation.keptPoint k ∈ movedDescending F i (threeIndex k) ∩
    movedAscending F i (N.matching i (threeIndex k))
  kept_transverse : ∀ k, Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
    (movedAscending F i (N.matching i (threeIndex k)))
    (movedDescending F i (threeIndex k)) (presentation.keptPoint k))

/-- Forgetting the new fields is valid at intersections; no global complex/belt
carrier equality is required or concluded. -/
def ExchangedChunkR4.toOld {F : ActionR4 I} {i : ℕ} (Z : ExchangedChunkR4 F i) :
    Section10H6.ExchangedChunk I i where
  triad := Z.triad
  certificate := Z.certificate
  exchange := Z.exchange
  side_eq := Z.side_eq
  side_chart_eq := Z.side_chart_eq
  presentation := Z.presentation
  threeIndex := Z.threeIndex
  twoIndex := Z.twoIndex
  matching_eq := Z.matching_eq
  descending_eq := Z.descending_eq
  ascending_eq := fun j j₀ h => by
    rw [Z.ascending_eq j, h]
    exact F.honest i j₀
  kept := fun k => by
    have h := Z.kept k
    rw [F.pairing_eq] at h
    exact h

/-- The extra all-column presentation equation is an explicit owner obligation.
The old action's delta and final pairing derive transversality at the old kept point. -/
def ExchangedChunkR4.ofOld {F : ActionR4 I} {i : ℕ} (Z : Section10H6.ExchangedChunk I i)
    (ha : ∀ j, Z.presentation.beltSphere j = movedAscending F i (Z.twoIndex j)) :
    ExchangedChunkR4 F i where
  triad := Z.triad
  certificate := Z.certificate
  exchange := Z.exchange
  side_eq := Z.side_eq
  side_chart_eq := Z.side_chart_eq
  presentation := Z.presentation
  threeIndex := Z.threeIndex
  twoIndex := Z.twoIndex
  matching_eq := Z.matching_eq
  descending_eq := Z.descending_eq
  ascending_eq := ha
  kept := fun k => by
    rw [F.pairing_eq]
    exact Z.kept k
  kept_transverse := fun k => by
    obtain ⟨p, he, ht⟩ := (F.final_delta i (Z.threeIndex k) (N.matching i (Z.threeIndex k))).1 rfl
    have hk : Z.presentation.keptPoint k = p := by
      have h : Z.presentation.keptPoint k ∈ movedDescending F i (Z.threeIndex k) ∩
          movedAscending F i (N.matching i (Z.threeIndex k)) := by
        rw [F.pairing_eq]
        exact Z.kept k
      rw [he] at h
      exact Set.mem_singleton_iff.mp h
    rw [hk]
    exact ht

/-- All columns, including both K sides, have kept points on final belts. -/
theorem ExchangedChunkR4.uses_every_column {F : ActionR4 I} {i : ℕ}
    (Z : ExchangedChunkR4 F i) (a : AIndex T i) :
    ∃ k, Z.presentation.keptPoint k ∈ movedAscending F i a := by
  let k := Z.threeIndex.symm ((N.matching i).symm a)
  refine ⟨k, ?_⟩
  have h := (Z.kept k).2
  simpa [k] using h

def oneChunkExchangeTargetR4 (F : ActionR4 I) (i : ℕ) : Prop := Nonempty (ExchangedChunkR4 F i)
def oneChunkProductTargetR4 (F : ActionR4 I) (i : ℕ) : Prop :=
  ∀ Z : ExchangedChunkR4 F i, Nonempty (TriadProductR3 Z.triad)
def oneChunkTargetR4 (F : ActionR4 I) (i : ℕ) : Prop :=
  ∃ Z : ExchangedChunkR4 F i, Nonempty (TriadProductR3 Z.triad)
def finiteChunksTargetR4 (F : ActionR4 I) : Prop :=
  ∀ (m n : ℕ) (Z : ∀ a : Fin n, ExchangedChunkR4 F (m+a.val)),
    Section10H6.SharedSeams (fun a => (Z a).triad) →
    ∃ p : ∀ a, TriadProductR3 (Z a).triad,
      ∀ a b (x : W U) (ha : x ∈ (Z a).triad.side) (hb : x ∈ (Z b).triad.side),
        Section10H6.productCoordinate (p a) ⟨x,(Z a).triad.side_in ha⟩ =
          Section10H6.productCoordinate (p b) ⟨x,(Z b).triad.side_in hb⟩

/-- Products transfer from the old target on the SAME triad. -/
theorem oneChunkProduct_of_old (F : ActionR4 I) (i : ℕ)
    (h : Section10H6.oneChunkProductTarget I i) : oneChunkProductTargetR4 F i :=
  fun Z => h Z.toOld

theorem finiteChunks_of_old (F : ActionR4 I)
    (h : Section10H6.finiteChunksTarget I) : finiteChunksTargetR4 F := by
  intro m n Z hs
  exact h m n (fun a => (Z a).toOld) hs

/-- Existence transfers only with the explicit new all-column equation. -/
theorem oneChunkExchange_of_old (F : ActionR4 I) (i : ℕ)
    (h : Section10H6.oneChunkExchangeTarget I i)
    (ha : ∀ Z : Section10H6.ExchangedChunk I i, ∀ j,
      Z.presentation.beltSphere j = movedAscending F i (Z.twoIndex j)) :
    oneChunkExchangeTargetR4 F i := by
  obtain ⟨Z⟩ := h
  exact ⟨ExchangedChunkR4.ofOld Z (ha Z)⟩

theorem oneChunk_of_old (F : ActionR4 I) (i : ℕ) (h : Section10H6.oneChunkTarget I i)
    (ha : ∀ Z : Section10H6.ExchangedChunk I i, ∀ j,
      Z.presentation.beltSphere j = movedAscending F i (Z.twoIndex j)) :
    oneChunkTargetR4 F i := by
  obtain ⟨Z, hp⟩ := h
  exact ⟨ExchangedChunkR4.ofOld Z (ha Z), hp⟩

structure CertifiedChunksR4 (F : ActionR4 I) where
  chunk : ∀ i, ExchangedChunkR4 F i
  product : ∀ i, TriadProductR3 (chunk i).triad
  cover : ∀ w : W U, ∃ i, w ∈ (chunk i).triad.carrier
  locallyFinite : LocallyFinite (fun i => (chunk i).triad.carrier)

def CertifiedChunksR4.toOld {F : ActionR4 I} (Cc : CertifiedChunksR4 F) : Section10H6.CertifiedChunks I where
  chunk := fun i => (Cc.chunk i).toOld
  product := Cc.product
  cover := Cc.cover
  locallyFinite := Cc.locallyFinite

def CertifiedChunksR4.system {F : ActionR4 I} (Cc : CertifiedChunksR4 F) : Section10H6.ChunkSystem U :=
  Cc.toOld.system

def CertifiedChunksR4.toCancelledChunksR3 {F : ActionR4 I} (Cc : CertifiedChunksR4 F) :
    CancelledChunksR3 I := Cc.toOld.toCancelledChunksR3

def h6ToH7TargetR4 (F : ActionR4 I) : Prop :=
  ∀ Cc : CertifiedChunksR4 F, Section10H6.Itinerary Cc.system → H7TargetR3 R

theorem h6ToH7_of_old (F : ActionR4 I) (h : Section10H6.h6ToH7Target I) : h6ToH7TargetR4 F :=
  fun Cc L => h Cc.toOld L

end Poincare4D.H456.LegacyH6

namespace Poincare4D.H456.PortH6
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open H3 Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open Section10H6 ProperCobordism
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintCore E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  {I : WhitneyActionR3 (N.toLegacy X) H M}

/-- H6 action data using the actual R4 H3 final-belt and normalized cellular records.
Whole-motion support/boundary/level remain in the explicit underlying complex action. -/
structure ActionR4 (I : WhitneyActionR3 (N.toLegacy X) H M) where
  flow : ThreadingContract.LocalMorseFlow R
  h3a : H3aCertificateR3 T
  whitney : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U
  belts : FinalBeltDataR4 flow h3a I.Bmove whitney
  belt_embedding : ∀ i a, Topology.IsEmbedding (belts.belt i a)
  belt_level : ∀ i a, range (belts.belt i a) ⊆ T.M2 i
  final_pairing : FinalPairingR4 X I.Bmove whitney I.Xmove belts
  cellular : CellularExportR4 B

def ActionR4.belt (F : ActionR4 I) := F.belts.belt

theorem ActionR4.honest (F : ActionR4 I) (i : ℕ) (j) :
    range (F.belt i (.inl j)) = H2R5PortH6.movedAscending I i (.inl j) :=
  F.belts.honest i j

theorem ActionR4.initialEmpty (F : ActionR4 I) : (B.raw.Bhandles 0).three = 0 :=
  F.cellular.initialEmpty

def movedDescending (F : ActionR4 I) (i : ℕ) (k : Fin (B.raw.Xhandles i).three) : Set (W U) :=
  H2R5PortH6.movedDescending I i k
/-- Retained complex-based carrier, used only by the intermediate delta calculation. -/
def movedComplexAscending (F : ActionR4 I) (i : ℕ) (a : AIndex T i) : Set (W U) :=
  H2R5PortH6.movedAscending I i a
/-- H6-facing ascending carriers are the final sphere ranges, for EVERY column. -/
def movedAscending (F : ActionR4 I) (i : ℕ) (a : AIndex T i) : Set (W U) :=
  range (F.belt i a)
def ActionR4.removed (F : ActionR4 I) (i : ℕ) : Set (W U) := I.removed i
def ActionR4.added (F : ActionR4 I) (i : ℕ) : Set (W U) := I.added i

theorem ActionR4.pairing_eq (F : ActionR4 I) (i : ℕ) (k) (a : AIndex T i) :
    movedDescending F i k ∩ movedAscending F i a =
      movedDescending F i k ∩ movedComplexAscending F i a := by
  rcases a with a | (a | a) <;> exact (F.final_pairing i k _).1

theorem ActionR4.pairing_transverse (F : ActionR4 I) (i : ℕ) (k) (a : AIndex T i)
    (hm : N.matching i k = a) (p : W U)
    (he : movedDescending F i k ∩ movedComplexAscending F i a = {p}) :
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
      (movedAscending F i a) (movedDescending F i k) p) := by
  rcases a with a | (a | a) <;> exact (F.final_pairing i k _).2 hm p he

theorem ActionR4.final_delta (F : ActionR4 I) (i : ℕ) (k) (a : AIndex T i) :
    (N.matching i k = a → ∃ p,
      movedDescending F i k ∩ movedAscending F i a = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
        (movedAscending F i a) (movedDescending F i k) p)) ∧
    (N.matching i k ≠ a → Disjoint (movedDescending F i k) (movedAscending F i a)) := by
  have hd : (N.matching i k = a → ∃ p,
      movedDescending F i k ∩ movedComplexAscending F i a = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
        (movedComplexAscending F i a) (movedDescending F i k) p)) ∧
      (N.matching i k ≠ a → Disjoint (movedDescending F i k) (movedComplexAscending F i a)) := by
    rcases a with a | (a | a) <;> exact I.delta i k _
  constructor
  · intro hm
    obtain ⟨p, he, _⟩ := hd.1 hm
    exact ⟨p, (F.pairing_eq i k a).trans he, F.pairing_transverse i k a hm p he⟩
  · intro hm
    rw [Set.disjoint_iff_inter_eq_empty]
    exact (F.pairing_eq i k a).trans (Set.disjoint_iff_inter_eq_empty.mp (hd.2 hm))

/-- Derived, rather than postulated as a removal equation. -/
theorem ActionR4.removed_zero (F : ActionR4 I) : F.removed 0 = ∅ := by
  exact H3.port_removed_zeroR4 F.cellular I

/-- The successor addition is unchanged, including at the initial chunk. -/
theorem ActionR4.added_eq_successor (F : ActionR4 I) (i : ℕ) :
    F.added i = ⋃ k, (I.Bmove (i+1)).map 1 '' B.BhandleTrace (i+1) k := rfl

theorem ActionR4.exchanged_zero (F : ActionR4 I) :
    exchangedCarrier (B.raw.z 0).carrier (F.removed 0) (F.added 0) =
      exchangedCarrier (B.raw.z 0).carrier ∅ (F.added 0) := by rw [F.removed_zero]

/-- Migrated record, preserving the old geometry and side markings, with final belts
for all presentation columns and transverse kept points on the actual final belts. -/
structure ExchangedChunkR4 (F : ActionR4 I) (i : ℕ) where
  triad : RelTriad U
  certificate : TopCertificate triad
  exchange : triad.carrier = exchangedCarrier (B.raw.z i).carrier (F.removed i) (F.added i)
  side_eq : triad.side = (B.raw.z i).side
  side_chart_eq : ∀ (x : triad.side) (hx : x.val ∈ (B.raw.z i).side),
    H2R5PortH6.sideCoordinate triad x = H2R5PortH6.sideCoordinate (B.raw.z i) ⟨x.val,hx⟩
  presentation : CancellingPresentation triad
  threeIndex : Fin presentation.three ≃ Fin (B.raw.Xhandles i).three
  twoIndex : Fin presentation.two ≃ AIndex T i
  matching_eq : ∀ k, twoIndex (presentation.matching k) = N.matching i (threeIndex k)
  descending_eq : ∀ k, presentation.attachingSphere k = movedDescending F i (threeIndex k)
  ascending_eq : ∀ j, presentation.beltSphere j = movedAscending F i (twoIndex j)
  kept : ∀ k, presentation.keptPoint k ∈ movedDescending F i (threeIndex k) ∩
    movedAscending F i (N.matching i (threeIndex k))
  kept_transverse : ∀ k, Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
    (movedAscending F i (N.matching i (threeIndex k)))
    (movedDescending F i (threeIndex k)) (presentation.keptPoint k))

/-- Forgetting the new fields is valid at intersections; no global complex/belt
carrier equality is required or concluded. -/
def ExchangedChunkR4.toOld {F : ActionR4 I} {i : ℕ} (Z : ExchangedChunkR4 F i) :
    H2R5PortH6.ExchangedChunk I i where
  triad := Z.triad
  certificate := Z.certificate
  exchange := Z.exchange
  side_eq := Z.side_eq
  side_chart_eq := Z.side_chart_eq
  presentation := Z.presentation
  threeIndex := Z.threeIndex
  twoIndex := Z.twoIndex
  matching_eq := Z.matching_eq
  descending_eq := Z.descending_eq
  ascending_eq := fun j j₀ h => by
    rw [Z.ascending_eq j, h]
    exact F.honest i j₀
  kept := fun k => by
    have h := Z.kept k
    rw [F.pairing_eq] at h
    exact h

/-- The extra all-column presentation equation is an explicit owner obligation.
The old action's delta and final pairing derive transversality at the old kept point. -/
def ExchangedChunkR4.ofOld {F : ActionR4 I} {i : ℕ} (Z : H2R5PortH6.ExchangedChunk I i)
    (ha : ∀ j, Z.presentation.beltSphere j = movedAscending F i (Z.twoIndex j)) :
    ExchangedChunkR4 F i where
  triad := Z.triad
  certificate := Z.certificate
  exchange := Z.exchange
  side_eq := Z.side_eq
  side_chart_eq := Z.side_chart_eq
  presentation := Z.presentation
  threeIndex := Z.threeIndex
  twoIndex := Z.twoIndex
  matching_eq := Z.matching_eq
  descending_eq := Z.descending_eq
  ascending_eq := ha
  kept := fun k => by
    rw [F.pairing_eq]
    exact Z.kept k
  kept_transverse := fun k => by
    obtain ⟨p, he, ht⟩ := (F.final_delta i (Z.threeIndex k) (N.matching i (Z.threeIndex k))).1 rfl
    have hk : Z.presentation.keptPoint k = p := by
      have h : Z.presentation.keptPoint k ∈ movedDescending F i (Z.threeIndex k) ∩
          movedAscending F i (N.matching i (Z.threeIndex k)) := by
        rw [F.pairing_eq]
        exact Z.kept k
      rw [he] at h
      exact Set.mem_singleton_iff.mp h
    rw [hk]
    exact ht

/-- All columns, including both K sides, have kept points on final belts. -/
theorem ExchangedChunkR4.uses_every_column {F : ActionR4 I} {i : ℕ}
    (Z : ExchangedChunkR4 F i) (a : AIndex T i) :
    ∃ k, Z.presentation.keptPoint k ∈ movedAscending F i a := by
  let k := Z.threeIndex.symm ((N.matching i).symm a)
  refine ⟨k, ?_⟩
  have h := (Z.kept k).2
  simpa [k] using h

def oneChunkExchangeTargetR4 (F : ActionR4 I) (i : ℕ) : Prop := Nonempty (ExchangedChunkR4 F i)
def oneChunkProductTargetR4 (F : ActionR4 I) (i : ℕ) : Prop :=
  ∀ Z : ExchangedChunkR4 F i, Nonempty (TriadProductR3 Z.triad)
def oneChunkTargetR4 (F : ActionR4 I) (i : ℕ) : Prop :=
  ∃ Z : ExchangedChunkR4 F i, Nonempty (TriadProductR3 Z.triad)
def finiteChunksTargetR4 (F : ActionR4 I) : Prop :=
  ∀ (m n : ℕ) (Z : ∀ a : Fin n, ExchangedChunkR4 F (m+a.val)),
    H2R5PortH6.SharedSeams (fun a => (Z a).triad) →
    ∃ p : ∀ a, TriadProductR3 (Z a).triad,
      ∀ a b (x : W U) (ha : x ∈ (Z a).triad.side) (hb : x ∈ (Z b).triad.side),
        H2R5PortH6.productCoordinate (p a) ⟨x,(Z a).triad.side_in ha⟩ =
          H2R5PortH6.productCoordinate (p b) ⟨x,(Z b).triad.side_in hb⟩

/-- Products transfer from the old target on the SAME triad. -/
theorem oneChunkProduct_of_old (F : ActionR4 I) (i : ℕ)
    (h : H2R5PortH6.oneChunkProductTarget I i) : oneChunkProductTargetR4 F i :=
  fun Z => h Z.toOld

theorem finiteChunks_of_old (F : ActionR4 I)
    (h : H2R5PortH6.finiteChunksTarget I) : finiteChunksTargetR4 F := by
  intro m n Z hs
  exact h m n (fun a => (Z a).toOld) hs

/-- Existence transfers only with the explicit new all-column equation. -/
theorem oneChunkExchange_of_old (F : ActionR4 I) (i : ℕ)
    (h : H2R5PortH6.oneChunkExchangeTarget I i)
    (ha : ∀ Z : H2R5PortH6.ExchangedChunk I i, ∀ j,
      Z.presentation.beltSphere j = movedAscending F i (Z.twoIndex j)) :
    oneChunkExchangeTargetR4 F i := by
  obtain ⟨Z⟩ := h
  exact ⟨ExchangedChunkR4.ofOld Z (ha Z)⟩

theorem oneChunk_of_old (F : ActionR4 I) (i : ℕ) (h : H2R5PortH6.oneChunkTarget I i)
    (ha : ∀ Z : H2R5PortH6.ExchangedChunk I i, ∀ j,
      Z.presentation.beltSphere j = movedAscending F i (Z.twoIndex j)) :
    oneChunkTargetR4 F i := by
  obtain ⟨Z, hp⟩ := h
  exact ⟨ExchangedChunkR4.ofOld Z (ha Z), hp⟩

structure CertifiedChunksR4 (F : ActionR4 I) where
  chunk : ∀ i, ExchangedChunkR4 F i
  product : ∀ i, TriadProductR3 (chunk i).triad
  cover : ∀ w : W U, ∃ i, w ∈ (chunk i).triad.carrier
  locallyFinite : LocallyFinite (fun i => (chunk i).triad.carrier)

def CertifiedChunksR4.toOld {F : ActionR4 I} (Cc : CertifiedChunksR4 F) : H2R5PortH6.CertifiedChunks I where
  chunk := fun i => (Cc.chunk i).toOld
  product := Cc.product
  cover := Cc.cover
  locallyFinite := Cc.locallyFinite

def CertifiedChunksR4.system {F : ActionR4 I} (Cc : CertifiedChunksR4 F) : H2R5PortH6.ChunkSystem U :=
  Cc.toOld.system

def CertifiedChunksR4.toCancelledChunksR3 {F : ActionR4 I} (Cc : CertifiedChunksR4 F) :
    CancelledChunksR3 I := Cc.toOld.toCancelledChunksR3

def h6ToH7TargetR4 (F : ActionR4 I) : Prop :=
  ∀ Cc : CertifiedChunksR4 F, H2R5PortH6.Itinerary Cc.system → H7TargetR3 R

theorem h6ToH7_of_old (F : ActionR4 I) (h : H2R5PortH6.h6ToH7Target I) : h6ToH7TargetR4 F :=
  fun Cc L => h Cc.toOld L

end Poincare4D.H456.PortH6

namespace Poincare4D.H456
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open H3 H45 Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open Section10H6 ProperCobordism
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {F : FlowExportR3 B} {Pk : PackageR3 B F} {Ho : H4Output Pk}
  (I : H5OutputR4 Pk Ho)
  (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
  (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.T.Nsmooth i 7) →
    (I.b.Bmove i).map t x = x)
  (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.T.N i 7) = Pk.T.N i 7)
  (G : CellularExportR4 B.core)

/-- Actual H45-to-H6 R4 interface, with every whole-motion premise explicit.
Normalization comes from the same cellular export, not from an arbitrary old blueprint. -/
def H5OutputR4.toPortR4 : PortH6.ActionR4 (I.toPortComplex hs hb hl) where
  flow := F.flow
  h3a := Pk.a
  whitney := I.b.whitney
  belts := I.belts
  belt_embedding := I.belt_embedding
  belt_level := I.belt_level
  final_pairing := I.final_pairing
  cellular := G

/-- Final-belt carrier equation, deliberately distinct from the complex adapter. -/
theorem toPort_finalBelt (i : ℕ) (a : AIndex Pk.T i) :
    PortH6.movedAscending (I.toPortR4 hs hb hl G) i a = I.finalAscending i a := rfl

theorem toPortR4_removed_zero : (I.toPortR4 hs hb hl G).removed 0 = ∅ :=
  (I.toPortR4 hs hb hl G).removed_zero

theorem toPortR4_exchanged_zero :
    exchangedCarrier (B.core.raw.z 0).carrier ((I.toPortR4 hs hb hl G).removed 0)
      ((I.toPortR4 hs hb hl G).added 0) =
      exchangedCarrier (B.core.raw.z 0).carrier ∅ ((I.toPortR4 hs hb hl G).added 0) := by
  rw [toPortR4_removed_zero I hs hb hl G]
end Poincare4D.H456
