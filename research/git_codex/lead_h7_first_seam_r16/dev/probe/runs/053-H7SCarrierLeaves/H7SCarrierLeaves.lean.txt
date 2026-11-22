import H7SFrame
import H2R5PortReductions
import H2R5ReindexR21

/-! Carrier inputs for H6. The transfer equations give cover and finiteness
once the corresponding pre-exchange carrier assertions have been supplied. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H7S

open Section10Skeleton Section10H6 OriginalCountableMorseDecomposition
open H1.Handle.H1F

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U}

def PreExchangeCoverLeaf (A : AnchoredH56 seed) : Prop :=
  ∀ x : W U, ∃ i, x ∈ (A.blueprint.raw.z i).carrier

def PreExchangeLocallyFiniteLeaf (A : AnchoredH56 seed) : Prop :=
  LocallyFinite fun i => (A.blueprint.raw.z i).carrier

def TraceInPreChunkLeaf (A : AnchoredH56 seed) : Prop :=
  ∀ i k, A.blueprint.BhandleTrace i k ⊆ (A.blueprint.raw.z i).carrier

/-- H2's typed R2.1 export already proves containment for its own core. -/
theorem traceInPreChunk_of_blueprintR21 (A : AnchoredH56 seed)
    {O : H1.H1Output (anchoredOriginalRealization seed)}
    (B : H2R5.BlueprintR21 O) (ends_eq : O.ends = A.ends)
    (bind : ends_eq ▸ B.core = A.blueprint) : TraceInPreChunkLeaf A := by
  have h (E' : Section10SkeletonR2.ImprovedEndsR2 (anchoredOriginalRealization seed))
      (eq : O.ends = E') :
      let K := (eq ▸ B.core : H2R5.BlueprintCore E')
      ∀ i k, K.BhandleTrace i k ⊆ (K.raw.z i).carrier := by
    cases eq
    exact H2R5.trace_in_chunk_coreR21
  unfold TraceInPreChunkLeaf
  rw [← bind]
  exact h A.ends ends_eq

theorem ambientCover_of_preExchangeCover (A : AnchoredH56 seed) (C : ExchangeFamily A.source)
    (cover : PreExchangeCoverLeaf A) : AmbientCoverLeaf C := by
  intro x
  obtain ⟨i, hi⟩ := cover x
  by_cases hx : x ∈ A.live.removed i
  · cases i with
    | zero =>
      rw [A.live.removed_zero] at hx
      exact hx.elim
    | succ j =>
      refine ⟨j, ?_⟩
      change x ∈ (C j).triad.carrier
      rw [(C j).exchange]
      refine Or.inr ?_
      change x ∈ A.action.added j
      rw [H2R5PortH6.added_eq_removed_succ]
      exact hx
  · refine ⟨i, ?_⟩
    change x ∈ (C i).triad.carrier
    rw [(C i).exchange]
    exact Or.inl (subset_closure ⟨hi, hx⟩)

private theorem locallyFinite_union_family {Y : Type} [TopologicalSpace Y]
    {S T : ℕ → Set Y} (hS : LocallyFinite S) (hT : LocallyFinite T) :
    LocallyFinite fun i => S i ∪ T i := by
  intro x
  obtain ⟨s, hs, fs⟩ := hS x
  obtain ⟨t, ht, ft⟩ := hT x
  refine ⟨s ∩ t, inter_mem hs ht, (fs.union ft).subset ?_⟩
  rintro i ⟨y, hy, hst⟩
  rcases hy with hy | hy
  · exact Or.inl ⟨y, hy, hst.1⟩
  · exact Or.inr ⟨y, hy, hst.2⟩

theorem added_subset_preChunk_or_support (A : AnchoredH56 seed)
    (trace : TraceInPreChunkLeaf A) (i : ℕ) :
    A.live.added i ⊆ (A.blueprint.raw.z (i + 1)).carrier ∪ (A.action.Bmove (i + 1)).support := by
  rw [A.live.added_eq_successor]
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  obtain ⟨y, hy, he⟩ := hk
  by_cases hs : x ∈ (A.action.Bmove (i + 1)).support
  · exact Or.inr hs
  · have hyx := ((A.action.Bmove (i + 1)).map 1).injective
      (he.trans ((A.action.Bmove (i + 1)).fixed_outside 1 x hs).symm)
    exact Or.inl (hyx ▸ trace (i + 1) k hy)

theorem localFiniteness_of_preExchange (A : AnchoredH56 seed) (C : ExchangeFamily A.source)
    (finite : PreExchangeLocallyFiniteLeaf A) (trace : TraceInPreChunkLeaf A) :
    LocalFinitenessLeaf C := by
  have hB : LocallyFinite (fun i => (A.action.Bmove i).support) :=
    A.action.local_supports.subset fun _ => subset_union_left
  have hShift : LocallyFinite
      (fun i => (A.blueprint.raw.z (i + 1)).carrier ∪ (A.action.Bmove (i + 1)).support) :=
    (locallyFinite_union_family finite hB).comp_injective Nat.succ_injective
  have hAdded : LocallyFinite (fun i => A.live.added i) :=
    hShift.subset (added_subset_preChunk_or_support A trace)
  apply (locallyFinite_union_family finite hAdded).subset
  intro i x hx
  change x ∈ (C i).triad.carrier at hx
  rw [(C i).exchange, exchangedCarrier] at hx
  exact hx.elim (fun hr => Or.inl <|
    closure_minimal sdiff_subset (A.blueprint.raw.z i).compact.isClosed hr) Or.inr

section LivePort

open H2R5 H3 H45 H456 H2R5Port
variable {O : H1.H1Output (anchoredOriginalRealization seed)}
  {B : BlueprintR21 O} {Q : JointExportR4 B} {Pk : PackageR4 B Q}
  {Ho : H4OutputR4 Pk}

/-- Exactly the support, boundary and level premises of the live H456 port. -/
structure LiveWholeMotionLeaf (I : H5OutputR4 Pk.toR3 Ho) : Prop where
  support : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target
  boundary : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.toR3.T.Nsmooth i 7) →
    (I.b.Bmove i).map t x = x
  level : ∀ i t, (I.b.Bmove i).map t '' (Pk.toR3.T.N i 7) = Pk.toR3.T.N i 7

def anchoredH56_of_live (I : H5OutputR4 Pk.toR3 Ho) (h : LiveWholeMotionLeaf I) :
    AnchoredH56 seed where
  ends := O.ends
  blueprint := B.core
  middle := Pk.toR3.T
  normalized := Pk.toR3.N
  configuration := Pk.toR3.C
  towers := Pk.toR3.X
  requests := Pk.toR3.J
  returned := Ho.H
  motion := I.motion
  action := I.toPortComplex h.support h.boundary h.level
  live := I.toPortR4 h.support h.boundary h.level Q.cellular

theorem traceInPreChunk_of_live (I : H5OutputR4 Pk.toR3 Ho) (h : LiveWholeMotionLeaf I) :
    TraceInPreChunkLeaf (anchoredH56_of_live I h) :=
  H2R5.trace_in_chunk_coreR21

theorem h7Target_of_liveLeaves (I : H5OutputR4 Pk.toR3 Ho) (h : LiveWholeMotionLeaf I) :
    H67Leaves (anchoredH56_of_live I h).source →
      H7TargetR3 (anchoredOriginalRealization seed) :=
  h7Target_of_leaves (anchoredH56_of_live I h)

end LivePort
end Poincare4D.H7S
