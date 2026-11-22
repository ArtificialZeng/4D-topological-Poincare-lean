import H345H6R2
import H2R5ReindexR21

/-! Cover and finiteness transfer for the literal R2 exchanges. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H345.R2
open OriginalCountableMorseDecomposition Section10Skeleton Section10H6
open H2R5 H3 H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Φ : FlowExportR3 B} {Pk : PackageR3 B Φ} {H : H4Read Pk}

def PreExchangeCoverLeaf (B : BlueprintR21 O) : Prop :=
  ∀ x : W U, ∃ i, x ∈ (B.core.raw.z i).carrier

def PreExchangeLocallyFiniteLeaf (B : BlueprintR21 O) : Prop :=
  LocallyFinite fun i => (B.core.raw.z i).carrier

theorem ambientCover_of_preExchangeCover (F : Action Pk H) (C : ExchangeFamily F.source)
    (cover : PreExchangeCoverLeaf B) : AmbientCoverLeaf C := by
  intro x
  obtain ⟨i, hi⟩ := cover x
  by_cases hx : x ∈ F.removed i
  · cases i with
    | zero =>
      rw [F.removed_zero] at hx
      exact hx.elim
    | succ j =>
      refine ⟨j, ?_⟩
      change x ∈ (C j).triad.carrier
      rw [(C j).exchange]
      refine Or.inr ?_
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

theorem added_subset_preChunk_or_support (F : Action Pk H)
    (i : ℕ) :
    F.added i ⊆ (B.core.raw.z (i + 1)).carrier ∪ (F.h5.b.Bmove (i + 1)).support := by
  rw [F.added_eq_successor]
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  obtain ⟨y, hy, he⟩ := hk
  by_cases hs : x ∈ (F.h5.b.Bmove (i + 1)).support
  · exact Or.inr hs
  · have hyx := ((F.h5.b.Bmove (i + 1)).map 1).injective
      (he.trans ((F.h5.b.Bmove (i + 1)).fixed_outside 1 x hs).symm)
    exact Or.inl (hyx ▸ H2R5.trace_in_chunk_coreR21 (i + 1) k hy)

theorem localFiniteness_of_preExchange (F : Action Pk H) (C : ExchangeFamily F.source)
    (finite : PreExchangeLocallyFiniteLeaf B) :
    LocalFinitenessLeaf C := by
  have hB : LocallyFinite (fun i => (F.h5.b.Bmove i).support) :=
    F.h5.x.local_supports.subset fun _ => subset_union_left
  have hShift : LocallyFinite
      (fun i => (B.core.raw.z (i + 1)).carrier ∪ (F.h5.b.Bmove (i + 1)).support) :=
    (locallyFinite_union_family finite hB).comp_injective Nat.succ_injective
  have hAdded : LocallyFinite (fun i => F.added i) :=
    hShift.subset (added_subset_preChunk_or_support F)
  apply (locallyFinite_union_family finite hAdded).subset
  intro i x hx
  change x ∈ (C i).triad.carrier at hx
  rw [(C i).exchange, exchangedCarrier] at hx
  exact hx.elim (fun hr => Or.inl <|
    closure_minimal sdiff_subset (B.core.raw.z i).compact.isClosed hr) Or.inr

end Poincare4D.H345.R2
